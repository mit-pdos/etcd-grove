/- The backup program has no package globals. Its package fact consists
of the initialization of its imports, including etcdutl's snapshot. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.Base

@[expose] public section
noncomputable section
namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup

open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup :=
  build_get_is_pkg_init_wf

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
end Perennial

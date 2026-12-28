/- The queue and barrier checks have no globals. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck :=
  build_get_is_pkg_init_wf

end init

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck
end Perennial

/- The standard library list has no package variables. -/
module

public import GeneratedProof.container.list

@[expose] public section
noncomputable section
namespace Perennial.container.list
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.container.list :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.container.list :=
  build_get_is_pkg_init_wf

end Perennial.container.list

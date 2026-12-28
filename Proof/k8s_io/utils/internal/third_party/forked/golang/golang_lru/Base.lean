/- The list-backed LRU has no package variables. -/
module

public import GeneratedProof.k8s_io.utils.internal.third_party.forked.golang.golang_lru
public import Proof.container.list.Base

@[expose] public section
noncomputable section
namespace Perennial.k8s_io.utils.internal.third_party.forked.golang.golang_lru
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.k8s_io.utils.internal.third_party.forked.golang.golang_lru :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.utils.internal.third_party.forked.golang.golang_lru :=
  build_get_is_pkg_init_wf

end Perennial.k8s_io.utils.internal.third_party.forked.golang.golang_lru

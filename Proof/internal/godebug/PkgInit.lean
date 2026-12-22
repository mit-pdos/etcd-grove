/- The package-initialization instance of `internal/godebug` (fact `True`; etcd-grove#94 pinC boot, 2026-12-16: `net/url`
imports it). Its only initializer step is the trusted `init`, a model that does nothing (`TrustedCode/internal/godebug.lean`); its package variables have no initializer. -/
module
public import GeneratedProof.internal.godebug
public import Perennial.Proof.internal.gomodel.Base
public import Proof.syscall.PkgInit

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace internal.godebug
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.internal.godebug :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.internal.godebug :=
  build_get_is_pkg_init_wf

end internal.godebug
end Perennial

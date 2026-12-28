/- The package-initialization instance of `internal/profile` (fact `True`: its variables: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.internal.profile
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.bytes.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.slices.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace internal.profile
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.internal.profile :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.internal.profile :=
  build_get_is_pkg_init_wf

end internal.profile
end Perennial

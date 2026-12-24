/- The package-initialization instance of `runtime/trace` (fact `True`: its variables: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.runtime.trace
public import Perennial.Proof.context.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.unsafe.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.slices.Base
public import Perennial.Proof.runtime.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace runtime.trace
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.runtime.trace :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.runtime.trace :=
  build_get_is_pkg_init_wf

end runtime.trace
end Perennial

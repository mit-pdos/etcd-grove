/- The package-initialization instance of `go_uber_org.zap.zapgrpc` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.go_uber_org.zap.zapgrpc
public import Perennial.Proof.fmt.Base
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_uber_org.zap.zapgrpc
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_uber_org.zap.zapgrpc :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_uber_org.zap.zapgrpc :=
  build_get_is_pkg_init_wf

end go_uber_org.zap.zapgrpc
end Perennial

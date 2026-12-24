/- The package-initialization instance of `gopkg_in.natefinch.lumberjack_v2` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.gopkg_in.natefinch.lumberjack_v2
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Proof.os.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.syscall.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace gopkg_in.natefinch.lumberjack_v2
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.gopkg_in.natefinch.lumberjack_v2 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.gopkg_in.natefinch.lumberjack_v2 :=
  build_get_is_pkg_init_wf

end gopkg_in.natefinch.lumberjack_v2
end Perennial

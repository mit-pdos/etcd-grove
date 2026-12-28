/- The package-initialization instance of `github_com.coreos.go_systemd.v22.daemon` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.github_com.coreos.go_systemd.v22.daemon
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.time.Base
public import Net.Proof.net.Base
public import Proof.golang_org.x.sys.unix.PkgInit
public import Proof.os.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace github_com.coreos.go_systemd.v22.daemon
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.coreos.go_systemd.v22.daemon :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.coreos.go_systemd.v22.daemon :=
  build_get_is_pkg_init_wf

end github_com.coreos.go_systemd.v22.daemon
end Perennial

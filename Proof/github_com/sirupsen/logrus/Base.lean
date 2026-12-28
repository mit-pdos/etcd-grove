/- The package-initialization instance of `github.com/sirupsen/logrus` (fact `True`: its variables: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.github_com.sirupsen.logrus
public import Perennial.Proof.fmt.Base
public import Proof.os.PkgInit
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.context.Base
public import Perennial.Proof.maps.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.runtime.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.io.Base
public import Proof.encoding.json.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.log.Base
public import Proof.golang_org.x.sys.unix.PkgInit
public import Perennial.Proof.slices.Base
public import Proof.bufio.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace github_com.sirupsen.logrus
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.sirupsen.logrus :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.sirupsen.logrus :=
  build_get_is_pkg_init_wf

end github_com.sirupsen.logrus
end Perennial

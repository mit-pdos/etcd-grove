/- The package-initialization instance of `github.com/coreos/go-systemd/v22/journal` (fact `True`: `journalSocket`, `unixConnPtr`, `onceConn`: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.github_com.coreos.go_systemd.v22.journal
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.encoding.binary.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.io.Base
public import Net.Proof.net.Base
public import Proof.os.PkgInit
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Proof.syscall.PkgInit
public import Perennial.Proof.unsafe.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace github_com.coreos.go_systemd.v22.journal
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.coreos.go_systemd.v22.journal :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.coreos.go_systemd.v22.journal :=
  build_get_is_pkg_init_wf

end github_com.coreos.go_systemd.v22.journal
end Perennial
